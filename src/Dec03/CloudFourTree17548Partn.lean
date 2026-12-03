import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree17548
def cn : Cut := ⟨17548,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def fn : AnnotatedLeaf := [⟨⟨29711039661368822,[11, 0, 6, 2, 1, 8, 5, 10]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2113031612201175,[11, 6, 2, 12, 1, 5, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨40233522764357938,[11, 6, 2, 7, 1, 4, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := (.branch (2,0) .done (.branch (0,0) (.branch (1,0) .done (.branch (2,1) .done .done)) .done))
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree17548
