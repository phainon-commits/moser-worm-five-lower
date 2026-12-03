import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree09916
def cn001010 : Cut := ⟨9916,[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-13992684042240132,-10763603109415486),(-5439393586742557,0),(-17221764975064777,-13992684042240132),(1359848396685639,2719696793371278),(-4305441243766195,0)]⟩
def fn001010 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 7, 1]⟩,.terminal⟩]
def tn001010 : CornerProof.Search := .done
theorem checkn001010 : CornerKernel.rawCheck fn001010 tn001010 cn001010.box = true := by decide +kernel
theorem arean001010 : StrictCut cn001010 := physical cn001010 fn001010 tn001010 checkn001010
end FifthStrict.CloudFourTree09916
