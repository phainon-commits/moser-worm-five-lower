import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree18409
def cn : Cut := ⟨18409,[(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]⟩
def fn : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := (.branch (2,1) (.branch (2,3) (.branch (1,3) .done (.branch (1,1) .done (.branch (2,0) (.branch (0,0) .done (.branch (1,0) .done .done)) .done))) .done) .done)
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree18409
