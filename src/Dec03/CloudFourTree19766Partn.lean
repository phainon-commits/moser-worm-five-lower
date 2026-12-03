import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree19766
def cn0 : Cut := ⟨19766,[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨17792815778021131,[0, 2, 7, 1, 8, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10786293780058639,[2, 7, 10, 1, 0, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨43478484479848164,[0, 2, 7, 1, 4]⟩,.terminal⟩]
def tn0 : CornerProof.Search := (.branch (1,0) (.branch (1,1) .done .done) .done)
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨19766,[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(-2719696793371279,0),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨9248289841103467,[0, 2, 7, 1, 8, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5606463441975134,[2, 7, 10, 1, 0, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22599100183921266,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨34603740570928067,[0, 6, 2, 1, 8, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨19766,[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(-5439393586742557,0),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn : WormCoverage.split cn.box 3 (-2719696793371279) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 3 (-2719696793371279) splitn arean0 arean1
end FifthStrict.CloudFourTree19766
