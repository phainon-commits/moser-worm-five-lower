import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree27959
def cn : Cut := ⟨27959,[(56593902016227524,66026219018932111),(141484755040568805,169781706048682566),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-21757574346970227,-5439393586742557),(-13804159038382760,-2318838596298434),(0,2719696793371278),(0,4305441243766194)]⟩
def fn : AnnotatedLeaf := [⟨⟨65284081652822490,[0, 8, 12, 1, 9, 6, 10, 4]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6773512385105445,[0, 2, 1, 9, 6, 4]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := (.branch (1,3) (.branch (1,0) (.branch (2,0) (.branch (2,3) .done .done) .done) .done) .done)
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree27959
